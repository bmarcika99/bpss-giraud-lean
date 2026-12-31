import QHD.StacksBridge.SingularAugmentation
import QHD.StacksBridge.BettiRealization
import Mathlib.Topology.Category.TopCat.EpiMono

/-! # The projection from singular cochains to sections of the sheaf

The sections comparison uses the unit of sheafification on the
top open. Test equality before sheafification using the stalk
isomorphism. The representatives are ambient rational cochains.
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

abbrev singularSections :=
  sectionsL (bettiRing V L) (bettiScalars V L) (singularPlus V L)

abbrev topPull (i : ℤ) :
    (cochains L V).X i ⟶ (cochains L (openSpace V ⊤)).X i :=
  transposeQ L (includedChains V ⊤ i)

abbrev topUnit (i : ℤ) :
    (cochains L (openSpace V ⊤)).X i ⟶ (singularSections V L).X i :=
  ((cochainAdjunction V L).unit.app (rawC V L i)).app (op ⊤)

theorem topPull_comm (i j : ℤ) :
    topPull V L i ≫ (cochains L (openSpace V ⊤)).d i j =
      (cochains L V).d i j ≫ topPull V L j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact (pullC_cob (L := L) (i := i) (⊤ : Opens V).inclusion' a j).symm

theorem topUnit_comm (i j : ℤ) :
    topUnit V L i ≫ (singularSections V L).d i j =
      (cochains L (openSpace V ⊤)).d i j ≫ topUnit V L j := by
  have e := (cochainAdjunction V L).unit.naturality (rawCochainD V L i j)
  exact congrArg (fun f : rawC V L i ⟶
    (PresheafOfModules.restrictScalars (scalarMap V L)).obj (singularSheaf V L j).val =>
      f.app (op ⊤)) e.symm

def singularProjection : cochains L V ⟶ singularSections V L where
  f i := topPull V L i ≫ topUnit V L i
  comm' i j _ := by
    rw [Category.assoc, topUnit_comm, ← Category.assoc, topPull_comm, Category.assoc]

variable {V L}

abbrev ambientGerm (x : V) {i : ℤ} (a : SCo L V i) : rawStalk x (rawC V L i) :=
  rawGerm x (rawC V L i) ⊤ trivial (pullC (⊤ : Opens V).inclusion' i a)

theorem projection_germ (x : V) {i : ℤ} (a : SCo L V i) :
    sectionGerm (bettiRing V L) (bettiScalars V L) (singularPlus V L) i x
      ((singularProjection V L).f i a) =
      germComparison x (rawC V L i) (ambientGerm x a) :=
  (TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens V) x trivial
    (CategoryTheory.toSheafify (Opens.grothendieckTopology V) (rawC V L i).presheaf)
    (pullC (⊤ : Opens V).inclusion' i a)).symm

theorem ambientGerm_restrict (x : V) {i : ℤ} (a : SCo L V i)
    (U : Opens V) (hx : x ∈ U) :
    ambientGerm x a = rawGerm x (rawC V L i) U hx (pullC U.inclusion' i a) := by
  let j : U ⟶ ⊤ := homOfLE le_top
  rw [← restrict_ambient j a]
  exact (TopCat.Presheaf.germ_res_apply (rawC V L i).presheaf j x hx
    (pullC (⊤ : Opens V).inclusion' i a)).symm

theorem ambientGerm_onto (x : V) (i : ℤ) (z : rawStalk x (rawC V L i)) :
    ∃ a : SCo L V i, ambientGerm x a = z := by
  obtain ⟨U, hx, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (rawC V L i).presheaf z
  letI : Mono U.inclusion' := (TopCat.mono_iff_injective _).mpr U.isOpenEmbedding.injective
  obtain ⟨a, ha⟩ := pullC_onto (L := L) (i := i) U.inclusion' t
  refine ⟨a, ?_⟩
  rw [ambientGerm_restrict x a U hx, ha]
  exact ht

theorem ambientGerm_eq (x : V) {i : ℤ} (a b : SCo L V i) :
    ambientGerm x a = ambientGerm x b ↔
      ∃ U : Opens V, x ∈ U ∧ AgreesOn i U a b := by
  constructor
  · intro h
    obtain ⟨U, hx, j, k, hk⟩ := TopCat.Presheaf.germ_eq (rawC V L i).presheaf
      (U := ⊤) (V := ⊤) x trivial trivial (pullC (⊤ : Opens V).inclusion' i a)
        (pullC (⊤ : Opens V).inclusion' i b) h
    change pullC (openInc j) i (pullC (⊤ : Opens V).inclusion' i a) =
      pullC (openInc k) i (pullC (⊤ : Opens V).inclusion' i b) at hk
    rw [restrict_ambient, restrict_ambient] at hk
    exact ⟨U, hx, fun z => LinearMap.congr_fun hk z⟩
  · rintro ⟨U, hx, h⟩
    have e : pullC U.inclusion' i a = pullC U.inclusion' i b := LinearMap.ext h
    rw [ambientGerm_restrict x a U hx, ambientGerm_restrict x b U hx, e]

theorem singularProjection_germs (V : TopCat.{0}) (L : Type) [Field L] [CharZero L] :
    RepresentsGerms (bettiRing V L) (bettiScalars V L) (singularPlus V L)
      (singularProjection V L) := by
  intro i x
  constructor
  · intro t
    obtain ⟨z, hz⟩ := (germComparison_bijective x (rawC V L i)).surjective t
    obtain ⟨a, ha⟩ := ambientGerm_onto x i z
    refine ⟨a, ?_⟩
    rw [projection_germ, ha]
    exact hz
  · intro a b
    have ha := projection_germ x a
    have hb := projection_germ x b
    constructor
    · intro h
      apply (ambientGerm_eq x a b).mp
      exact (germComparison_bijective x (rawC V L i)).injective
        (ha.symm.trans (h.trans hb))
    · intro h
      have hab := (ambientGerm_eq x a b).mpr h
      exact (ha.trans
        (congrArg (ConcreteCategory.hom (germComparison x (rawC V L i))) hab)).trans hb.symm

end QHD.StacksBridge.HodgeComparison
