import QHD.StacksBridge.SurfaceEuler
import QHD.StacksBridge.NormalQuasicoherence
import QHD.StacksBridge.NormalEquations
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic

/-! # Proper cohomology and coherence of the two kernels

Both the normal derivative on a resolution and the projection to the
defect on the compactification have quasi-coherent targets. Only
coherence of the ambient tangent sheaf is needed for either kernel.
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

theorem coherent_kernel_to_qc [IsLocallyNoetherian X] {T Q : X.Modules}
    [T.IsCoherent] [Q.IsQuasicoherent] (a : T ⟶ Q) : (kernel a).IsCoherent := by
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (kernel a).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel a
  exact Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono (kernel.ι a)

attribute [local instance] normalSum_qc

open QHD.Numerical

theorem OpenCech.NormalEquations.log_coherent
    {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} [IsNoetherianRing A] [IsProper f]
    {Y : ι → EmbeddedLine ρ f} {T : X.Modules} [T.IsQuasicoherent] [T.IsCoherent]
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    (D : OpenCech.NormalEquations Y M T V) : D.presentation.logSheaf.IsCoherent := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact coherent_kernel_to_qc D.presentation.derivative

end QHD.StacksBridge

#print axioms QHD.StacksBridge.overFieldIso
#print axioms QHD.StacksBridge.surface_finite_of_proper
#print axioms QHD.StacksBridge.coherent_kernel_to_qc
#print axioms QHD.StacksBridge.OpenCech.NormalEquations.log_coherent
