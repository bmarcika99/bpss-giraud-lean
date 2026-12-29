import QHD.StacksBridge.LineShift
import QHD.StacksBridge.LogKernel
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.BiproductQuasicoherent

/-! # Quasi-coherence of the actual normal sum

Use the Stacks binary biproduct result and induction on the list that
defines normalSum. For the empty list use the free sheaf on the empty
index set, as in Stacks HigherDirectImage.Basic, avoiding an extra
dependency on higher direct images. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ZeroObject

universe u v
namespace QHD.StacksBridge
open QHD.Numerical
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u}
    [Field K] [CommRing A] {X : Scheme.{u}} {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

private theorem zero_qc (X : Scheme.{u}) : (0 : X.Modules).IsQuasicoherent := by
  have hz : IsZero (_root_.SheafOfModules.free (R := X.ringCatSheaf) (PEmpty.{u+1})) :=
    IsInitial.isZero (IsInitial.ofUnique
      (h := fun G => Equiv.unique (β := PEmpty.{u+1} → G.sections) G.freeHomEquiv))
  have h : IsZero (show _root_.SheafOfModules.{u} X.ringCatSheaf from (0 : X.Modules)) :=
    isZero_zero X.Modules
  exact (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (h.iso hz).symm inferInstance

theorem normalList_qc (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) (l : List ι) :
    (normalList Y M l).IsQuasicoherent := by
  induction l with
  | nil => exact zero_qc X
  | cons i l ih =>
    letI := (Y i).push_qc (M.entry i i)
    letI : (normalList Y M l).IsQuasicoherent := ih
    rw [normalList]
    exact AlgebraicGeometry.directSum_isQuasicoherent_scheme _ _

theorem normalSum_qc (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) :
    (normalSum Y M).IsQuasicoherent :=
  normalList_qc Y M _

end QHD.StacksBridge

#print axioms QHD.StacksBridge.normalSum_qc
