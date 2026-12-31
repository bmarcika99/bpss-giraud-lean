import QHD.StacksBridge.LocalResolutions
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ConstantRingBridge
import StacksFrontier.AlgebraicGeometry.SheafifyCommRing.BasicUnconditional
import Mathlib.Topology.Sheaves.Sheafify

/-! # The constant coefficient sheaf in the BPSS comparison

Sheafify modules along the map from the constant presheaf of rings
to the constant sheaf. The image of the free rank-one presheaf
represents sections and hence identifies canonically with the unit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open Stacks.Cohomology.CechSheaf (abSheaf)

variable (V : TopCat.{0}) (L : Type) [Field L]

abbrev bettiRing : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0} :=
  Stacks.ConstantSheaf.constantRingSheaf (Opens.grothendieckTopology V) L

abbrev bettiBase := ringSheaf (bettiRing V L)

abbrev scalarPresheaf : (Opens V)ᵒᵖ ⥤ RingCat.{0} :=
  AlgebraicGeometry.SheafOfModules.ringPresheaf
    (Stacks.ConstantSheaf.constantRingPresheaf (Opens V) L)

abbrev scalarMap : scalarPresheaf V L ⟶ (bettiBase V L).obj :=
  Stacks.ConstantSheaf.constantRingSheafMap (Opens.grothendieckTopology V) L

abbrev bettiScalars : L →+* SectionRing (bettiBase V L) ⊤ :=
  ((scalarMap V L).app (op ⊤)).hom

abbrev rawModules := PresheafOfModules.{0} (scalarPresheaf V L)

abbrev bettiModules := _root_.SheafOfModules.{0} (bettiBase V L)

abbrev sheafifyC : rawModules V L ⥤ bettiModules V L :=
  PresheafOfModules.sheafification (R := bettiBase V L) (scalarMap V L)

abbrev cochainAdjunction :
    sheafifyC V L ⊣ (_root_.SheafOfModules.forget (bettiBase V L) ⋙
      PresheafOfModules.restrictScalars (scalarMap V L)) :=
  PresheafOfModules.sheafificationAdjunction (R := bettiBase V L) (scalarMap V L)

abbrev rawUnit : rawModules V L := PresheafOfModules.unit (scalarPresheaf V L)

abbrev bettiUnit : bettiModules V L := _root_.SheafOfModules.unit (bettiBase V L)

def coefficientHomEquiv (M : bettiModules V L) :
    ((sheafifyC V L).obj (rawUnit V L) ⟶ M) ≃ (bettiUnit V L ⟶ M) :=
  (((cochainAdjunction V L).homEquiv (rawUnit V L) M).trans
    (PresheafOfModules.unitHomEquiv _)).trans
      (_root_.SheafOfModules.unitHomEquiv M).symm

theorem coefficientHomEquiv_comp {M N : bettiModules V L}
    (f : (sheafifyC V L).obj (rawUnit V L) ⟶ M) (g : M ⟶ N) :
    coefficientHomEquiv V L N (f ≫ g) = coefficientHomEquiv V L M f ≫ g := by
  let R := (_root_.SheafOfModules.forget (bettiBase V L) ⋙
    PresheafOfModules.restrictScalars (scalarMap V L))
  apply (_root_.SheafOfModules.unitHomEquiv N).injective
  have hleft :
      (_root_.SheafOfModules.unitHomEquiv N) (coefficientHomEquiv V L N (f ≫ g)) =
        PresheafOfModules.unitHomEquiv (R.obj N)
          ((cochainAdjunction V L).homEquiv (rawUnit V L) N (f ≫ g)) := by
    change (_root_.SheafOfModules.unitHomEquiv N)
      ((_root_.SheafOfModules.unitHomEquiv N).symm
        (PresheafOfModules.unitHomEquiv (R.obj N)
          ((cochainAdjunction V L).homEquiv (rawUnit V L) N (f ≫ g)))) =
      PresheafOfModules.unitHomEquiv (R.obj N)
        ((cochainAdjunction V L).homEquiv (rawUnit V L) N (f ≫ g))
    rw [Equiv.apply_symm_apply]
  have hmid :
      PresheafOfModules.unitHomEquiv (R.obj N)
          ((cochainAdjunction V L).homEquiv (rawUnit V L) N (f ≫ g)) =
        _root_.SheafOfModules.sectionsMap g
          (PresheafOfModules.unitHomEquiv (R.obj M)
            ((cochainAdjunction V L).homEquiv (rawUnit V L) M f)) := by
    rw [(cochainAdjunction V L).homEquiv_naturality_right]
    apply PresheafOfModules.sections_ext
    intro U
    rfl
  have hright :
      (_root_.SheafOfModules.unitHomEquiv N) (coefficientHomEquiv V L M f ≫ g) =
        _root_.SheafOfModules.sectionsMap g
          (PresheafOfModules.unitHomEquiv (R.obj M)
            ((cochainAdjunction V L).homEquiv (rawUnit V L) M f)) := by
    rw [_root_.SheafOfModules.unitHomEquiv_comp_apply]
    change _root_.SheafOfModules.sectionsMap g
      ((_root_.SheafOfModules.unitHomEquiv M)
        ((_root_.SheafOfModules.unitHomEquiv M).symm
          (PresheafOfModules.unitHomEquiv (R.obj M)
            ((cochainAdjunction V L).homEquiv (rawUnit V L) M f)))) =
      _root_.SheafOfModules.sectionsMap g
        (PresheafOfModules.unitHomEquiv (R.obj M)
          ((cochainAdjunction V L).homEquiv (rawUnit V L) M f))
    rw [Equiv.apply_symm_apply]
  exact hleft.trans (hmid.trans hright.symm)

def coefficientIso : bettiUnit V L ≅ (sheafifyC V L).obj (rawUnit V L) where
  hom := coefficientHomEquiv V L _ (𝟙 _)
  inv := (coefficientHomEquiv V L _).symm (𝟙 _)
  hom_inv_id := by
    rw [← coefficientHomEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (coefficientHomEquiv V L _).injective
    rw [coefficientHomEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]

end QHD.StacksBridge.HodgeComparison
