import QHD.StacksBridge.SurfaceEuler
import QHD.StacksBridge.NormalCoherence
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic

/-! # Proper cohomology on compact surfaces

Compare the proper cohomology over the field with the surface Euler
characteristic interface. The kernel coherence lemmas are reexported
from NormalCoherence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.AffineBase Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}

def overFieldIso (p : X ⟶ Spec (.of K)) (G : X.Modules) (n : ℕ) :
    cohomologyOverField K p G n ≅ surfaceH p n G := by
  rw [cohomologyOverField_eq_restrictScalars_appTop]
  exact ModuleCat.restrictScalarsComp'App (RingHom.id K) (baseRingHom K p)
    (baseRingHom K p) rfl (((AlgebraicGeometry.moduleGlobalSections X).rightDerived n).obj G)

theorem surface_finite_of_proper (p : X ⟶ Spec (.of K)) [IsProper p]
    (G : X.Modules) [G.IsCoherent] : SurfaceFinite p G := by
  have fin (n : ℕ) : FiniteDimensional K (surfaceH p n G) := by
    letI := finiteDimensional_cohomologyOverField_of_isProper K p G n
    let e := (overFieldIso p G n).toLinearEquiv.symm
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  exact ⟨⟨fin 0,fin 1⟩,fin 2⟩


end QHD.StacksBridge

#print axioms QHD.StacksBridge.overFieldIso
#print axioms QHD.StacksBridge.surface_finite_of_proper
#print axioms QHD.StacksBridge.coherent_kernel_to_qc
#print axioms QHD.StacksBridge.OpenCech.NormalEquations.log_coherent
