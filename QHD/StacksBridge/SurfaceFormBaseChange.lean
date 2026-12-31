import QHD.StacksBridge.FieldCohomologyExtension
import QHD.StacksBridge.SurfaceField
import QHD.StacksBridge.LineAdjunction
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The three algebraic columns after extension of scalars

The sheaves on the right are the structure sheaf, relative cotangent
sheaf and exterior powers on the new scheme itself. The comparison of
differentials on the cartesian square identifies the pulled-back sheaves.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 340000

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (g : Y ⟶ X) (r : Y ⟶ Spec (.of L))
  (sq : IsPullback g r p (Spec.algebraMap K L))

def differentialExtensionIso :
    (Scheme.Modules.pullback g).obj p.relativeDifferentials ≅ r.relativeDifferentials := by
  letI := isIso_relativeDifferentialsMap_of_isPullback g r p (Spec.algebraMap K L) sq
  exact asIso (relativeDifferentialsMap g p r (Spec.algebraMap K L) sq.w)

def formExtensionIso (i : ℕ) :
    (Scheme.Modules.pullback g).obj (relativeDifferentialForms p i) ≅
      relativeDifferentialForms r i := by
  have h := isIso_relativeDifferentialsMap_of_isPullback g r p (Spec.algebraMap K L) sq
  letI := isIso_relativeDifferentialFormsMap g p r (Spec.algebraMap K L) sq.w h i
  exact asIso (relativeDifferentialFormsMap g p r (Spec.algebraMap K L) sq.w i)

variable [IsSeparated p] [QuasiCompact p]

def surfaceExtension (F : X.Modules) [F.IsQuasicoherent] {G : Y.Modules}
    (e : (Scheme.Modules.pullback g).obj F ≅ G) (q : ℕ) :
    (L ⊗[K] surfaceH p q F) ≃ₗ[L] surfaceH r q G :=
  (LinearEquiv.baseChange K L _ _ (overFieldIso p F q).toLinearEquiv.symm).trans
    ((fieldCohomologyExtension p g r sq F q).trans
      ((overFieldIso r _ q).toLinearEquiv.trans (fieldEquiv (RingHom.id L) r q e)))

def functionExtension (q : ℕ) :
    (L ⊗[K] surfaceH p q (structureModule X)) ≃ₗ[L] surfaceH r q (structureModule Y) :=
  surfaceExtension p g r sq (structureModule X)
    (Stacks.PullbackAlgebra.pullbackUnitIso g.toLRSHom.toShHom) q

def covectorExtension (q : ℕ) :
    (L ⊗[K] surfaceH p q p.relativeDifferentials) ≃ₗ[L] surfaceH r q r.relativeDifferentials := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials p
  exact surfaceExtension p g r sq p.relativeDifferentials (differentialExtensionIso p g r sq) q

def formExtension (i q : ℕ) :
    (L ⊗[K] surfaceH p q (relativeDifferentialForms p i)) ≃ₗ[L]
      surfaceH r q (relativeDifferentialForms r i) := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials p
  letI : (relativeDifferentialForms p i).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_exteriorPower p.relativeDifferentials i
  exact surfaceExtension p g r sq (relativeDifferentialForms p i) (formExtensionIso p g r sq i) q

def volumeExtension (q : ℕ) :
    (L ⊗[K] surfaceH p q (canonicalTwo p)) ≃ₗ[L] surfaceH r q (canonicalTwo r) :=
  formExtension p g r sq 2 q

end QHD.StacksBridge.HodgeComparison
