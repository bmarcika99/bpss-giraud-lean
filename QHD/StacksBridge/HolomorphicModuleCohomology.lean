import QHD.StacksBridge.HolomorphicStructure
import QHD.StacksBridge.HolomorphicColumns
import QHD.StacksBridge.FormChangeOfRings

/-! # Cohomology over the holomorphic structure sheaf

Compare the module sheaf over holomorphic functions and the corresponding
term of the holomorphic complex over the constant sheaf. The underlying map
is the unit of sheafification of the presheaf of forms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

variable (V : TopCat.{0}) [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E)

abbrev holoModuleH (q : ℕ) : ModuleCat.{0} ℂ :=
  sectionsH (holoStructure V) (holoScalars V) (holoModuleSheaf V R) q

theorem formUnderlyingMap_scalar (z : ℂ) :
    (_root_.SheafOfModules.toSheaf _).map
      (scalarOnModule (holoStructure V) (holoScalarMap V) z (holoModuleSheaf V R)) ≫
        formUnderlyingMap V R =
      formUnderlyingMap V R ≫ (_root_.SheafOfModules.toSheaf _).map
        (scalarOnModule (bettiRing V ℂ) (scalarMap V ℂ) z (holomorphicForms V R)) := by
  apply (sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  letI : Module ℂ
      (((sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).obj
        ((_root_.SheafOfModules.toSheaf _).obj (holoModuleSheaf V R))).obj U) :=
    inferInstanceAs (Module ℂ ((rawForms V R).obj U))
  exact map_smul (formUnit R V U.unop).hom z a

def holoModuleEquiv (q : ℕ) :
    holoModuleH V R q ≃ₗ[ℂ] formCohomology V R q := by
  letI := formUnderlyingMap_iso V R
  exact linearChangeOfRings (holoStructure V) (holoScalarMap V)
    (bettiRing V ℂ) (scalarMap V ℂ) (holoModuleSheaf V R) (holomorphicForms V R)
    (asIso (formUnderlyingMap V R)) (formUnderlyingMap_scalar V R) q

theorem holoModuleH_vanish_iff (q : ℕ) :
    Subsingleton (formCohomology V R q) ↔ Subsingleton (holoModuleH V R q) := by
  constructor
  · intro h
    letI := h
    exact ⟨fun _ _ => (holoModuleEquiv V R q).injective (Subsingleton.elim _ _)⟩
  · intro h
    letI := h
    exact ⟨fun _ _ => (holoModuleEquiv V R q).symm.injective (Subsingleton.elim _ _)⟩

end QHD.StacksBridge.HodgeComparison
