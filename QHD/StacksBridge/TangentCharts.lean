import QHD.StacksBridge.TangentAction
import QHD.StacksBridge.AmbientFrames

/-! # The canonical ambient data of a resolution

The tangent sheaf is fixed as the dual of the relative differentials.
The data on the cover consist of opens and principal equations.
Properness over an affine base gives affineness of the intersection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData} {V : Cover X}

theorem Cover.affine_intersection (V : Cover X) (f : X ⟶ Spec (.of A)) [IsProper f] :
    IsAffineOpen V.over := by
  have hsep : IsSeparated (f ≫ terminal.from (Spec (.of A))) := inferInstance
  rw [terminal.comp_from] at hsep
  letI : X.IsSeparated := ⟨hsep⟩
  exact V.affineU.inf V.affineV

structure TangentCharts (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (M : Intersection ι) (V : Cover X) where
  divisors : CartierConfiguration Y E M
  opens : LineOpens Y E V
  onU : ∀ i, ComponentEquation E i ⟨V.U,V.affineU⟩
  onV : ∀ i, ComponentEquation E i ⟨V.V,V.affineV⟩

namespace TangentCharts

variable [IsProper f] (D : TangentCharts Y E M V)

def ambient :
    letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
    letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
    AmbientData Y E M (tangentSheaf (resolutionOver ρ f)) V := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  let u : OverBase ρ f V.U := sectionAlgebra_overBase ρ f V.U
  let v : OverBase ρ f V.V := sectionAlgebra_overBase ρ f V.V
  let w : OverBase ρ f V.over := sectionAlgebra_overBase ρ f V.over
  exact {
    divisors := D.divisors
    opens := ⟨D.opens,u,v⟩
    affineOver := V.affine_intersection f
    onU := D.onU
    onV := D.onV
    left := Tangent.action ρ f u
    right := Tangent.action ρ f v
    common := Tangent.action ρ f w
    left_res := Tangent.action_restricts ρ f V.l u w
    right_res := Tangent.action_restricts ρ f V.r v w }

end TangentCharts
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Cover.affine_intersection
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.ambient
