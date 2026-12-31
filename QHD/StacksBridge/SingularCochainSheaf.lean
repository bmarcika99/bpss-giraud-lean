import QHD.StacksBridge.SingularLocalExact
import QHD.StacksBridge.SingularCoefficientSheaf

/-! # The sheaf of singular cochains and its augmentation

First take actual singular cochains on each open, with pullback as
restriction. Sheafify the differentials and the constant cochains
over the same coefficient sheaf as the analytic complex.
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

open QHD.Deformation.RationalHomology

variable (V : TopCat.{0}) (L : Type) [Field L] [CharZero L]

def openCochains (i : ℤ) : (Opens V)ᵒᵖ ⥤ ModuleCat.{0} L where
  obj U := values L ((chains (openSpace V U.unop)).X i)
  map f := transposeQ L ((chainPush (openInc f.unop)).f i)
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact pullC_id (V := openSpace V U.unop) (L := L) (i := i) a
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact pullC_comp (L := L) (i := i) (openInc g.unop) (openInc f.unop) a

abbrev rawC (i : ℤ) : rawModules V L :=
  Stacks.ConstantSheaf.ofConstantRingPresheaf (openCochains V L i)

def rawCochainD (i j : ℤ) : rawC V L i ⟶ rawC V L j where
  app U := (cochains L (openSpace V U.unop)).d i j
  naturality {U D} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (pullC_cob (L := L) (i := i) (openInc f.unop) a j).symm

def rawAug : rawUnit V L ⟶ rawC V L 0 where
  app U := (ModuleCat.ofHom (constLinear L (openSpace V U.unop)) :
    ModuleCat.of L L ⟶ values L ((chains (openSpace V U.unop)).X 0))
  naturality {U D} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact (pullC_const (L := L) (openInc f.unop) a).symm

theorem rawCochainD_shape (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel i j) :
    rawCochainD V L i j = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  exact (cochains L (openSpace V U.unop)).shape i j h

theorem rawCochainD_sq (i j k : ℤ) :
    rawCochainD V L i j ≫ rawCochainD V L j k = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  exact (cochains L (openSpace V U.unop)).d_comp_d i j k

theorem rawAug_d : rawAug V L ≫ rawCochainD V L 0 1 = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact constC_closed (L := L) (openSpace V U.unop) a

theorem rawC_negative {i : ℤ} (hi : i < 0) : IsZero (rawC V L i) := by
  rw [IsZero.iff_id_eq_zero]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact negative_cochain (L := L) (V := openSpace V U.unop) hi a

abbrev singularSheaf (i : ℤ) : bettiModules V L := (sheafifyC V L).obj (rawC V L i)

def singularComplex : CochainComplex (bettiModules V L) ℤ where
  X := singularSheaf V L
  d i j := (sheafifyC V L).map (rawCochainD V L i j)
  shape i j h := by rw [rawCochainD_shape V L i j h, Functor.map_zero]
  d_comp_d' i j k _ _ := by rw [← Functor.map_comp, rawCochainD_sq, Functor.map_zero]

theorem singularComplex_ge : (singularComplex V L).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (sheafifyC V L).map_isZero (rawC_negative V L hi)

def singularPlus : Resolution (bettiRing V L) :=
  ⟨singularComplex V L, ⟨0, singularComplex_ge V L⟩⟩

abbrev augmentZero : bettiUnit V L ⟶ singularSheaf V L 0 :=
  (coefficientIso V L).hom ≫ (sheafifyC V L).map (rawAug V L)

theorem augmentZero_d (k : ℤ) (hk : (ComplexShape.up ℤ).Rel 0 k) :
    augmentZero V L ≫ (singularComplex V L).d 0 k = 0 := by
  have e : k = 1 := (show (0 : ℤ) + 1 = k from hk).symm
  subst k
  change ((coefficientIso V L).hom ≫ (sheafifyC V L).map (rawAug V L)) ≫
    (sheafifyC V L).map (rawCochainD V L 0 1) = 0
  rw [Category.assoc, ← Functor.map_comp, rawAug_d, Functor.map_zero, comp_zero]

def singularAugmentation : coefficients (bettiRing V L) ⟶ singularPlus V L :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle (K := singularComplex V L)
    (j := 0) (augmentZero V L) (augmentZero_d V L))

abbrev singleCoefficientIso :
    (coefficients (bettiRing V L)).obj.X 0 ≅ (sheafifyC V L).obj (rawUnit V L) :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (bettiUnit V L) ≪≫
    coefficientIso V L

theorem singularAugmentation_zero : (singularAugmentation V L).hom.f 0 =
    (singleCoefficientIso V L).hom ≫ (sheafifyC V L).map (rawAug V L) := by
  change (HomologicalComplex.mkHomFromSingle (K := singularComplex V L)
    (j := 0) (augmentZero V L) (augmentZero_d V L)).f 0 = _
  rw [HomologicalComplex.mkHomFromSingle_f]
  exact (Category.assoc _ _ _).symm

end QHD.StacksBridge.HodgeComparison
