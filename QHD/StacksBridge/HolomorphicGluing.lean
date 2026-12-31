import QHD.StacksBridge.HolomorphicSheaves
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Sections before and after sheafification

Glue point values in their own frames. Holomorphicity in a fixed
chart is local by readForm_congr. This also identifies sections
after extending the scalars from the constant presheaf of rings.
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

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E)

theorem form_glue {ι : Type} (U : ι → Opens V) (a : ∀ i, formModule R (U i))
    (ha : ∀ i j, restrictForm R (inf_le_left : U i ⊓ U j ≤ U i) (a i) =
      restrictForm R (inf_le_right : U i ⊓ U j ≤ U j) (a j)) :
    ∃! b : formModule R (iSup U), ∀ i, restrictForm R (le_iSup U i) b = a i := by
  classical
  have cov (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  choose j hj using cov
  let f : ↥(iSup U) → E := fun x => (a (j x)).val ⟨x.val, hj x⟩
  have hf (x : ↥(iSup U)) (i : ι) (h : x.val ∈ U i) :
      f x = (a i).val ⟨x.val, h⟩ := by
    exact congrArg (fun t : formModule R (U (j x) ⊓ U i) =>
      t.val ⟨x.val, hj x, h⟩) (ha (j x) i)
  have smooth : f ∈ formModule R (iSup U) := by
    intro k x hx hk
    let y : ↥(iSup U) := ⟨x, hx⟩
    have e := readForm_congr R (a (j y)).val f (le_iSup U (j y))
      (fun z hz => (hf ⟨z, le_iSup U (j y) hz⟩ (j y) hz).symm)
      hk (show x ∈ U (j y) from hj y)
    exact ((a (j y)).property k x (hj y) hk).congr_of_eventuallyEq e.symm
  refine ⟨⟨f, smooth⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf ⟨x.val, le_iSup U i x.property⟩ i x.property
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun t : formModule R (U (j x)) => t.val ⟨x.val, hj x⟩) (hb (j x))

variable (W : TopCat.{0}) [ChartedSpace CPlane W]

theorem rawForms_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology W)
      (rawForms W R).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    ((rawForms W R).presheaf : TopCat.Presheaf AddCommGrpCat.{0} W)).mpr
  intro ι U a ha
  exact form_glue R U a ha

abbrev formSections (U : Opens W) : ModuleCat.{0} ℂ :=
  (ModuleCat.restrictScalars ((scalarMap W ℂ).app (op U)).hom).obj
    ((holomorphicForms W R).val.obj (op U))

abbrev formUnit (U : Opens W) : ModuleCat.of ℂ (formModule R U) ⟶ formSections R W U :=
  ((cochainAdjunction W ℂ).unit.app (rawForms W R)).app (op U)

theorem formUnit_bijective (U : Opens W) : Function.Bijective (formUnit R W U) := by
  letI : IsIso (CategoryTheory.toSheafify (Opens.grothendieckTopology W)
      (rawForms W R).presheaf) :=
    CategoryTheory.isIso_toSheafify _ (rawForms_isSheaf R W)
  exact ConcreteCategory.bijective_of_isIso
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology W)
      (rawForms W R).presheaf).app (op U))

def formUnitEquiv (U : Opens W) : formModule R U ≃ₗ[ℂ] formSections R W U :=
  LinearEquiv.ofBijective (formUnit R W U).hom (formUnit_bijective R W U)

end QHD.StacksBridge.HodgeComparison
