import QHD.StacksBridge.RelativeTangentDefectSupport
import QHD.StacksBridge.PuncturedCohomology

/-! # The higher rows of Leray for a proper surface modification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.TopDegreeBaseChange
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 430000
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {Y Z : Scheme.{u}} (ρ : Z ⟶ Y)

variable [IsProper ρ] (F : Z.Modules) [F.IsQuasicoherent]

theorem higherImage_supported (x : Y)
    (away : ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (n : ℕ) (hn : 0 < n) : PointSectionSupport (((Scheme.Modules.pushforward ρ).rightDerived n).obj F) x := by
  let R := ((Scheme.Modules.pushforward ρ).rightDerived n).obj F
  have vanish (y : Y) (hy : y ≠ x) : IsZero (R.presheaf.stalk y) := by
    let e := (Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward ρ) n).app F
    have hz := isZero_stalk_rightDerivedPlus_of_fiber_dimension_le_zero ρ y (away y hy) F
      (n : ℤ) (by exact_mod_cast hn)
    let z : (Y : TopCat) := y
    exact hz.of_iso ((TopCat.Presheaf.stalkFunctor Ab z).mapIso
      ((Scheme.Modules.toPresheaf Y).mapIso e))
  intro U hx
  refine ⟨fun a b => ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext R.isSheaf
  intro y hy
  have hz := vanish y (fun e => hx (e ▸ hy))
  obtain ⟨W,hw,i,j,he⟩ := R.presheaf.germ_eq (U := U) (V := U) y hy hy a b
    ((AddCommGrpCat.subsingleton_of_isZero hz).elim _ _)
  have hij := Subsingleton.elim i j
  subst j
  exact ⟨W,i.le,hw,he⟩

end QHD.StacksBridge.Leray
