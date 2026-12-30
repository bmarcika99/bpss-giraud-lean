import QHD.StacksBridge.LinePairing
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
import StacksFrontier.AlgebraicGeometry.Reflexive.Basic

/-! # Evaluation of relative tangent sections

The relative tangent sheaf and its affine section pairing do not require
flatness of a family, cotangent base change, or a smoothing comparison. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {X S : Scheme.{u}}

abbrev relativeTangentSheaf (p : X ⟶ S) : X.Modules :=
  dualSheaf p.relativeDifferentials

/-- Evaluation on an affine open identifies sections of the actual dual
with the algebraic dual of sections of the source. -/
def affineDualSections (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(dualSheaf F,U) ≃ₗ[Γ(X,U)] (Γ(F,U) →ₗ[Γ(X,U)] Γ(X,U)) := by
  letI : (structureModule X).IsQuasicoherent := inferInstance
  exact LinearEquiv.ofBijective
    (OpenCech.LinePairing.evaluate F (structureModule X) U)
    (OpenCech.LinePairing.evaluate_bijective F (structureModule X) hU)

/-- Evaluation of a tangent section on a cotangent section. The same
map is defined on nonaffine opens; on affines it is a linear equivalence
in the tangent argument (`affineDualSections`). -/
abbrev tangentEvaluation (p : X ⟶ S) (U : X.Opens)
    (s : Γ(relativeTangentSheaf p,U)) (w : Γ(p.relativeDifferentials,U)) : Γ(X,U) :=
  OpenCech.LinePairing.evaluate p.relativeDifferentials (structureModule X) U s w

end QHD.StacksBridge
