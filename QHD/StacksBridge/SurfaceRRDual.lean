import QHD.StacksBridge.SurfaceRRTwist
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerWedgeDuality
import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import StacksFrontier.AlgebraicGeometry.InternalHomCoherent.FirstVariable
import StacksFrontier.AlgebraicGeometry.InternalHomLocalKernel.Basic
import StacksFrontier.AlgebraicGeometry.InvertibleDual.FiniteLocallyFreeHomSection

/-! # The surface Euler formula for the dual bundle

In rank two the perfect wedge pairing identifies E with det E ⊗ Eᵛ.
Apply the twist formula with the inverse determinant, cancelling the
determinant by evaluation. This step uses no cohomological duality.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

variable {K : Type u} [Field K] {X : Scheme.{u}}

theorem dual_line (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (dualSheaf L) := by
  letI := hL
  exact Stacks.SheafOfModules.Invertible.isInvertible_dualSheaf X.presheaf X.ringCatIsSheaf L

def evalIso (L : X.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    tensor (dualSheaf L) L ≅ unit X := by
  letI := hL
  exact @asIso _ _ _ _ (Stacks.SheafOfModules.evaluation X.presheaf X.ringCatIsSheaf L)
    (Stacks.SheafOfModules.Invertible.isIso_evaluation X.presheaf X.ringCatIsSheaf L)

variable (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

theorem det_line :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (det E) :=
  Scheme.Modules.isInvertible_exteriorPower_self E 2

/-- Precompose the internal Hom with the degree-one identification and
then use the perfect pairing in bidegree (1,1). -/
def detTensorDualIso : tensor (det E) (dualSheaf E) ≅ E := by
  let A := Scheme.Modules.exteriorAlgebra E
  let S := Stacks.SheafOfModules.WedgeDuality.toRingedSite
    (Opens.grothendieckTopology X) X.sheaf
  let i := Scheme.Modules.exteriorPowerOneIsoSelf E
  let hW : IsIso (Stacks.SheafOfModules.WedgeDuality.wedgeHom A 1 1) :=
    Stacks.SheafOfModules.WedgeDuality.isIso_wedgeHom _
      (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra E) 1 1
  let w : Scheme.Modules.exteriorPower E 1 ≅
      RingedSite.internalHomSheaf S (Scheme.Modules.exteriorPower E 1) (det E) :=
    @asIso _ _ _ _ (Stacks.SheafOfModules.WedgeDuality.wedgeHom A 1 1) hW
  let a : tensor (det E) (dualSheaf E) ≅ RingedSite.internalHomSheaf S E (det E) :=
    Stacks.SheafOfModules.tensorDualIsoSheafHomOfRank E (det E) 2
  let b : RingedSite.internalHomSheaf S E (det E) ≅
      RingedSite.internalHomSheaf S (Scheme.Modules.exteriorPower E 1) (det E) :=
    ((Stacks.SheafOfModules.InternalHom.internalHomFirstFunctor S (det E)).mapIso i).unop
  exact a ≪≫ b ≪≫ w.symm ≪≫ i

/-- In rank two the inverse determinant twist is the actual dual. -/
def inverseDetTwistIso : tensor (dualSheaf (det E)) E ≅ dualSheaf E :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).obj
      (dualSheaf (det E))).mapIso (detTensorDualIso E).symm ≪≫
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      X.ringCatIsSheaf (dualSheaf (det E)) (det E) (dualSheaf E)).symm ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor X.sheaf).mapIso
      (evalIso (det E) (det_line E))).app (dualSheaf E) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf
      X.ringCatIsSheaf (dualSheaf E)

/-- On a proper reduced surface the Euler difference between Eᵛ and E
is exactly the Euler difference between the two determinant lines. -/
theorem dual_chi (p : X ⟶ Spec (.of K)) [IsProper p] [AlgebraicGeometry.IsReduced X]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) :
    chi p (dualSheaf E) - chi p E = chi p (dualSheaf (det E)) - chi p (det E) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI := det_rank E
  have hInv := dual_line (det E) (det_line E)
  have hc : (dualSheaf (det E)).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ _ hInv
  have he := coherent p E 2
  have ht := Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf E he
  have h := defect_line p E hd (dualSheaf (det E)) hInv
  rw [defect_unit p E] at h
  unfold defect at h
  rw [chi_iso p (tensor_coherent hc he) ht (inverseDetTwistIso E),
    chi_iso p (tensor_coherent hc (coherent p (det E) 1)) (unit_coherent p)
      (evalIso (det E) (det_line E))] at h
  omega

end QHD.StacksBridge.SurfaceRR
