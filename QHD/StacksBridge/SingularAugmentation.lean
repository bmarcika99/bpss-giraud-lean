import QHD.StacksBridge.SingularCochainSheaf
import QHD.StacksBridge.CochainStalks
import QHD.StacksBridge.AugmentedQuasiIso

/-! # The augmentation is a quasi-isomorphism on stalks -/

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

open QHD.Deformation.RationalHomology

variable {V : TopCat.{0}} (L : Type) [Field L] [CharZero L] (x : V)

theorem stalk_constants_injective :
    Function.Injective (cochainStalkMap x (rawAug V L)) := by
  apply cochainStalk_injective
  intro U hx
  exact constC_injective (L := L) (V := openSpace V U) ⟨x, hx⟩

theorem stalk_constants_exact (hlc : LocallyContractibleSpace V)
    (a : cochainStalk x (rawC V L 0))
    (ha : cochainStalkMap x (rawCochainD V L 0 1) a = 0) :
    ∃ c : cochainStalk x (rawUnit V L), cochainStalkMap x (rawAug V L) c = a := by
  refine cochainStalk_lift x (rawAug V L) (rawCochainD V L 0 1) ?_ a ha
  intro U hx t ht
  obtain ⟨D, j, hd, hnull⟩ := local_null hlc hx
  obtain ⟨c, hc⟩ := pullC_locally_constant (L := L) (openInc j) hnull t ht
  exact ⟨D, j, hd, c, hc⟩

theorem stalk_positive_exact (hlc : LocallyContractibleSpace V) (i : ℤ) (hi : 0 < i)
    (a : cochainStalk x (rawC V L i))
    (ha : cochainStalkMap x (rawCochainD V L i (i+1)) a = 0) :
    ∃ b : cochainStalk x (rawC V L (i-1)),
      cochainStalkMap x (rawCochainD V L (i-1) i) b = a := by
  refine cochainStalk_lift x (rawCochainD V L (i-1) i)
    (rawCochainD V L i (i+1)) ?_ a ha
  intro U hx t ht
  obtain ⟨D, j, hd, hnull⟩ := local_null hlc hx
  obtain ⟨b, hb⟩ := pullC_primitive (L := L) (openInc j) hnull hi t ht
  exact ⟨D, j, hd, b, hb⟩

abbrev stalkAugmentation :=
  ((bettiStalk x L).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (singularAugmentation V L).hom

abbrev stalkCoefficientIso := (bettiStalk x L).mapIso (singleCoefficientIso V L)

theorem stalkAugmentation_zero : (stalkAugmentation L x).f 0 =
    (stalkCoefficientIso L x).hom ≫ cochainStalkMap x (rawAug V L) := by
  change (bettiStalk x L).map ((singularAugmentation V L).hom.f 0) =
    (bettiStalk x L).map (singleCoefficientIso V L).hom ≫
      (bettiStalk x L).map ((sheafifyC V L).map (rawAug V L))
  calc
    (bettiStalk x L).map ((singularAugmentation V L).hom.f 0) =
        (bettiStalk x L).map
          ((singleCoefficientIso V L).hom ≫ (sheafifyC V L).map (rawAug V L)) := by
      exact congrArg ((bettiStalk x L).map) (singularAugmentation_zero V L)
    _ = (bettiStalk x L).map (singleCoefficientIso V L).hom ≫
        (bettiStalk x L).map ((sheafifyC V L).map (rawAug V L)) :=
      by simp only [Functor.map_comp]

/-- No separation, countability, or compactness assumption enters the
local comparison. Local contractibility suffices in all degrees. -/
theorem singularAugmentation_stalk (hlc : LocallyContractibleSpace V) :
    QuasiIso (stalkAugmentation L x) := by
  have he := ConcreteCategory.bijective_of_isIso (stalkCoefficientIso L x).hom
  apply augmented_quasiIso
  · intro i hi
    exact (bettiStalk x L).map_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 (bettiUnit V L) i hi)
  · intro i hi
    exact (bettiStalk x L).map_isZero ((sheafifyC V L).map_isZero (rawC_negative V L hi))
  · rw [stalkAugmentation_zero]
    exact (stalk_constants_injective L x).comp he.injective
  · intro a ha
    obtain ⟨c, hc⟩ := stalk_constants_exact L x hlc a ha
    obtain ⟨b, hb⟩ := he.surjective c
    refine ⟨b, ?_⟩
    rw [stalkAugmentation_zero]
    change (cochainStalkMap x (rawAug V L)).hom
      ((stalkCoefficientIso L x).hom.hom b) = a
    rw [hb]
    exact hc
  · exact stalk_positive_exact L x hlc

theorem singularAugmentation_locallyIso (hlc : LocallyContractibleSpace V) :
    LocallyIso (bettiRing V L) (singularAugmentation V L) :=
  fun y => singularAugmentation_stalk L y hlc

theorem singularAugmentation_quasiIso (hlc : LocallyContractibleSpace V) :
    QuasiIso (singularAugmentation V L).hom :=
  AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso (bettiBase V L)
    _ (singularAugmentation_locallyIso L hlc)

end QHD.StacksBridge.HodgeComparison
