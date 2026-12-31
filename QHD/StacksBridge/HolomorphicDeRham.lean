import QHD.StacksBridge.HolomorphicSheaves
import QHD.StacksBridge.ThreeTermCochain
import QHD.StacksBridge.SingularAugmentation

/-! # The augmented holomorphic de Rham complex of a complex surface

The augmentation is from the same constant sheaf used in the singular
resolution. The comparison on stalks needs no compactness hypothesis.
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

open scoped Manifold ContDiff

variable (V : TopCat.{0}) [ChartedSpace CPlane V]
  [IsManifold 𝓘(ℂ, CPlane) ∞ V]

abbrev holomorphicRow : ShortComplex (bettiModules V ℂ) :=
  ShortComplex.mk (holomorphicD V gradientOp) (holomorphicD V curlOp) (holomorphicD_sq V)

abbrev holomorphicDeRham : CochainComplex (bettiModules V ℂ) ℤ :=
  threeTermCochain (holomorphicRow V)

def holomorphicPlus : Resolution (bettiRing V ℂ) :=
  ⟨holomorphicDeRham V, ⟨0, threeTerm_ge (holomorphicRow V)⟩⟩

theorem holomorphicPlus_ge : (holomorphicPlus V).obj.IsStrictlyGE 0 :=
  threeTerm_ge (holomorphicRow V)

theorem holomorphicPlus_vanish (i : ℤ) (hi : 2 < i) :
    IsZero ((holomorphicPlus V).obj.X i) :=
  threeTerm_vanish (holomorphicRow V) (.inr hi)

abbrev holomorphicAugZero : bettiUnit V ℂ ⟶ holomorphicForms V functionLaw :=
  (coefficientIso V ℂ).hom ≫ (sheafifyC V ℂ).map (rawHolomorphicAug V)

theorem holomorphicAugZero_d (k : ℤ) (hk : (ComplexShape.up ℤ).Rel 0 k) :
    holomorphicAugZero V ≫ (holomorphicDeRham V).d 0 k = 0 := by
  have e : k = 1 := (show (0 : ℤ) + 1 = k from hk).symm
  subst k
  change ((coefficientIso V ℂ).hom ≫ (sheafifyC V ℂ).map (rawHolomorphicAug V)) ≫
    (sheafifyC V ℂ).map (rawFormD V gradientOp) = 0
  rw [Category.assoc, ← Functor.map_comp, rawHolomorphicAug_d, Functor.map_zero, comp_zero]

def holomorphicAugmentation : coefficients (bettiRing V ℂ) ⟶ holomorphicPlus V :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle (K := holomorphicDeRham V)
    (j := 0) (holomorphicAugZero V) (holomorphicAugZero_d V))

theorem holomorphicAugmentation_zero : (holomorphicAugmentation V).hom.f 0 =
    (singleCoefficientIso V ℂ).hom ≫ (sheafifyC V ℂ).map (rawHolomorphicAug V) := by
  change (HomologicalComplex.mkHomFromSingle (K := holomorphicDeRham V)
    (j := 0) (holomorphicAugZero V) (holomorphicAugZero_d V)).f 0 = _
  rw [HomologicalComplex.mkHomFromSingle_f]
  exact (Category.assoc _ _ _).symm

variable {V} (x : V)

abbrev holomorphicStalkAug :=
  ((bettiStalk x ℂ).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (holomorphicAugmentation V).hom

theorem holomorphicStalkAug_zero : (holomorphicStalkAug x).f 0 =
    (stalkCoefficientIso ℂ x).hom ≫ cochainStalkMap x (rawHolomorphicAug V) := by
  change (bettiStalk x ℂ).map ((holomorphicAugmentation V).hom.f 0) =
    (bettiStalk x ℂ).map (singleCoefficientIso V ℂ).hom ≫
      (bettiStalk x ℂ).map ((sheafifyC V ℂ).map (rawHolomorphicAug V))
  calc
    (bettiStalk x ℂ).map ((holomorphicAugmentation V).hom.f 0) =
        (bettiStalk x ℂ).map
          ((singleCoefficientIso V ℂ).hom ≫ (sheafifyC V ℂ).map (rawHolomorphicAug V)) := by
      exact congrArg ((bettiStalk x ℂ).map) (holomorphicAugmentation_zero V)
    _ = (bettiStalk x ℂ).map (singleCoefficientIso V ℂ).hom ≫
        (bettiStalk x ℂ).map ((sheafifyC V ℂ).map (rawHolomorphicAug V)) := by
      simp only [Functor.map_comp]

/-- Holomorphic Poincaré lemma, including exactness at the top forms. -/
theorem holomorphicAugmentation_stalk : QuasiIso (holomorphicStalkAug x) := by
  have he := ConcreteCategory.bijective_of_isIso (stalkCoefficientIso ℂ x).hom
  apply augmented_quasiIso
  · intro i hi
    exact (bettiStalk x ℂ).map_isZero (HomologicalComplex.isZero_single_obj_X
      (ComplexShape.up ℤ) 0 (bettiUnit V ℂ) i hi)
  · intro i hi
    exact (bettiStalk x ℂ).map_isZero (threeTerm_vanish (holomorphicRow V) (.inl hi))
  · rw [holomorphicStalkAug_zero]
    exact (holo_constants_injective x).comp he.injective
  · intro a ha
    obtain ⟨c, hc⟩ := holo_constants_exact x a ha
    obtain ⟨b, hb⟩ := he.surjective c
    refine ⟨b, ?_⟩
    rw [holomorphicStalkAug_zero]
    change (cochainStalkMap x (rawHolomorphicAug V)).hom
      ((stalkCoefficientIso ℂ x).hom.hom b) = a
    rw [hb]
    exact hc
  · intro i hi a ha
    rcases (show i = 1 ∨ i = 2 ∨ 2 < i by omega) with rfl | rfl | h
    · exact holo_one_exact x a ha
    · exact holo_two_exact x a
    · have hzero := (bettiStalk x ℂ).map_isZero (holomorphicPlus_vanish V i h)
      let stalkTerm :=
        (((bettiStalk x ℂ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (holomorphicPlus V).obj).X i
      have hsub : Subsingleton stalkTerm :=
        ModuleCat.subsingleton_of_isZero hzero
      exact ⟨0, hsub.elim _ _⟩

variable (V)

theorem holomorphic_poincare :
    LocallyIso (bettiRing V ℂ) (holomorphicAugmentation V) :=
  fun y => holomorphicAugmentation_stalk y

theorem holomorphicAugmentation_quasiIso :
    QuasiIso (holomorphicAugmentation V).hom :=
  AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso (bettiBase V ℂ)
    _ (holomorphic_poincare V)

end QHD.StacksBridge.HodgeComparison
