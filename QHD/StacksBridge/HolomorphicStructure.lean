import QHD.StacksBridge.HolomorphicModule
import QHD.StacksBridge.HolomorphicGluing

/-! # The sheaf of holomorphic rings and its modules of forms

The presheaves of additive groups defining these modules are precisely the
ones used to construct the holomorphic de Rham complex by sheafification.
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

def holoStructurePresheaf : TopCat.Presheaf CommRingCat.{0} V where
  obj U := CommRingCat.of (↥(holoRing U.unop))
  map f := CommRingCat.ofHom (restrictHolo f.unop.le)
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

theorem holoStructure_isSheaf : (holoStructurePresheaf V).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (holoStructurePresheaf V)).mpr
  intro ι U a ha
  exact form_glue functionLaw U a ha

def holoStructure : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0} :=
  ⟨holoStructurePresheaf V, holoStructure_isSheaf V⟩

def holoScalarMap : scalarPresheaf V ℂ ⟶ (ringSheaf (holoStructure V)).obj where
  app U := RingCat.ofHom (algebraMap ℂ (↥(holoRing U.unop)))
  naturality {_ _} _ := RingCat.hom_ext (RingHom.ext fun _ => rfl)

abbrev holoScalars : ℂ →+* SectionRing (ringSheaf (holoStructure V)) ⊤ :=
  ((holoScalarMap V).app (op ⊤)).hom

def holoModuleSheaf : _root_.SheafOfModules.{0} (ringSheaf (holoStructure V)) := by
  letI : ∀ U, Module ((ringSheaf (holoStructure V)).obj.obj U)
      ((rawForms V R).presheaf.obj U) :=
    fun U => inferInstanceAs (Module (↥(holoRing U.unop)) (formsOver R U.unop))
  exact ⟨PresheafOfModules.ofPresheaf (R := (ringSheaf (holoStructure V)).obj)
    (rawForms V R).presheaf (fun {_ _} f g a => restrictForm_scale R f.unop.le g a),
    rawForms_isSheaf R V⟩

def formUnderlyingMap :
    (_root_.SheafOfModules.toSheaf _).obj (holoModuleSheaf V R) ⟶
      (_root_.SheafOfModules.toSheaf _).obj (holomorphicForms V R) :=
  ⟨CategoryTheory.toSheafify (Opens.grothendieckTopology V) (rawForms V R).presheaf⟩

theorem formUnderlyingMap_iso : IsIso (formUnderlyingMap V R) := by
  letI : IsIso ((sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).map
      (formUnderlyingMap V R)) :=
    CategoryTheory.isIso_toSheafify _ (rawForms_isSheaf R V)
  exact (fullyFaithfulSheafToPresheaf _ AddCommGrpCat.{0}).isIso_of_isIso_map _

end QHD.StacksBridge.HodgeComparison
