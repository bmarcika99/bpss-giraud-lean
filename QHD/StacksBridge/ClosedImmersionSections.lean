import QHD.StacksBridge.OpenSectionsBasic
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.DerivedPushforwardComparison
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme
import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic

/-! # Sections of a closed-immersion pullback

The affine surjectivity of the pullback unit is a property of
quasi-coherent modules. It is independent of the deformation-theoretic
application to relative tangent sheaves. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped ModuleCat.Algebra

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 550000

variable {X X' Z : Scheme.{u}}

/-- The pullback unit on sections over an entire inverse image. -/
abbrev fibreUnitSection (i : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (s : Γ(F,U)) : Γ((Scheme.Modules.pullback i).obj F,i ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F).val.app (op U) s

theorem fibreUnitSection_smul (i : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (s : Γ(F,U)) :
    fibreUnitSection i F U (r • s) = i.app U r • fibreUnitSection i F U s := by
  have e := (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F).val.app
    (op U)).hom.map_smul r s
  first
  | exact e
  | exact e.trans (ModuleCat.restrictScalars.smul_def _ _ _)

/-- Affine surjectivity of the closed-immersion unit for a quasi-coherent module. -/
theorem fibreUnitSection_surjective_of_qc (i : Z ⟶ X) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (fibreUnitSection i F U) := by
  letI : ((Scheme.Modules.pullback i).obj F).IsQuasicoherent := inferInstance
  let G := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)
  letI : G.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      i ((Scheme.Modules.pullback i).obj F)
  let a : F ⟶ G := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F
  letI : Epi a := Stacks.ClosedImmersion.epi_unit_app i F
  letI : (kernel a).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel a
  let C := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have he : C.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact a) inferInstance inferInstance
  exact OpenCech.lift_affine he hU

end QHD.StacksBridge

#print axioms QHD.StacksBridge.fibreUnitSection_surjective_of_qc
