import QHD.StacksBridge.ComponentCohomology
import QHD.StacksBridge.NormalQuasicoherence
import QHD.StacksBridge.NormalEquations
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.QcohLimits.Basic

/-! # Coherence of the logarithmic tangent kernel

Coherence of the kernel of a morphism to a quasi-coherent target,
including the logarithmic tangent kernel of the normal equations.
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

#print axioms QHD.StacksBridge.coherent_kernel_to_qc
#print axioms QHD.StacksBridge.OpenCech.NormalEquations.log_coherent
