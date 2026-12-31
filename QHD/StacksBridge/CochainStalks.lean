import QHD.StacksBridge.SingularCoefficientSheaf

/-! # Exactness on germs after sheafification of modules

Use the additive stalk isomorphism for sheafification. A germ killed
by a differential has a representative in the kernel after shrinking.
The primitive may require a second shrinking.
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

variable {V : TopCat.{0}} {L : Type} [Field L] (x : V)
  {P Q T : rawModules V L}

abbrev rawStalk (P : rawModules V L) : AddCommGrpCat.{0} :=
  TopCat.Presheaf.stalk P.presheaf x

abbrev rawStalkMap (f : P ⟶ Q) : rawStalk x P ⟶ rawStalk x Q :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
    ((PresheafOfModules.toPresheaf (scalarPresheaf V L)).map f)

abbrev rawGerm (P : rawModules V L) (U : Opens V) (hx : x ∈ U) :
    P.presheaf.obj (op U) ⟶ rawStalk x P :=
  TopCat.Presheaf.germ P.presheaf U x hx

theorem rawStalkMap_germ (f : P ⟶ Q) {U : Opens V} (hx : x ∈ U)
    (a : P.obj (op U)) :
    rawStalkMap x f (rawGerm x P U hx a) = rawGerm x Q U hx (f.app (op U) a) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx
    ((PresheafOfModules.toPresheaf (scalarPresheaf V L)).map f) a

theorem raw_kernel_germ (g : Q ⟶ T) (z : rawStalk x Q) (hz : rawStalkMap x g z = 0) :
    ∃ (U : Opens V) (hx : x ∈ U) (a : Q.obj (op U)),
      g.app (op U) a = 0 ∧ rawGerm x Q U hx a = z := by
  obtain ⟨D, hd, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q.presheaf z
  have he := (rawStalkMap_germ x g hd t).symm.trans hz
  obtain ⟨U, hu, j, k, hk⟩ := TopCat.Presheaf.germ_eq T.presheaf
    (U := D) (V := D) x hd hd (g.app (op D) t) 0
    (he.trans (map_zero (rawGerm x T D hd).hom).symm)
  refine ⟨U, hu, Q.map j.op t, ?_, TopCat.Presheaf.germ_res_apply Q.presheaf j x hu t⟩
  exact (PresheafOfModules.naturality_apply g j.op t).trans
    (hk.trans (map_zero (T.presheaf.map k.op).hom))

theorem rawStalk_injective (f : P ⟶ Q)
    (h : ∀ U : Opens V, x ∈ U → Function.Injective (f.app (op U))) :
    Function.Injective (rawStalkMap x f) := by
  apply (injective_iff_map_eq_zero (rawStalkMap x f).hom).mpr
  intro z hz
  obtain ⟨U, hx, a, ha, e⟩ := raw_kernel_germ x f z hz
  have haz : a = 0 := h U hx (ha.trans (map_zero (f.app (op U)).hom).symm)
  subst a
  exact e.symm.trans (map_zero (rawGerm x P U hx).hom)

theorem rawStalk_lift (f : P ⟶ Q) (g : Q ⟶ T)
    (h : ∀ (U : Opens V), x ∈ U → ∀ a : Q.obj (op U), g.app (op U) a = 0 →
      ∃ (D : Opens V) (j : D ⟶ U), x ∈ D ∧
        ∃ b : P.obj (op D), f.app (op D) b = Q.map j.op a)
    (z : rawStalk x Q) (hz : rawStalkMap x g z = 0) :
    ∃ y : rawStalk x P, rawStalkMap x f y = z := by
  obtain ⟨U, hx, a, ha, e⟩ := raw_kernel_germ x g z hz
  obtain ⟨D, j, hd, b, hb⟩ := h U hx a ha
  refine ⟨rawGerm x P D hd b, ?_⟩
  rw [rawStalkMap_germ, hb]
  exact (TopCat.Presheaf.germ_res_apply Q.presheaf j x hd a).trans e

abbrev bettiStalk (L : Type) [Field L] :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor (bettiBase V L) x

abbrev cochainStalk (P : rawModules V L) :=
  (bettiStalk x L).obj ((sheafifyC V L).obj P)

abbrev cochainStalkMap (f : P ⟶ Q) : cochainStalk x P ⟶ cochainStalk x Q :=
  (bettiStalk x L).map ((sheafifyC V L).map f)

abbrev germComparison (P : rawModules V L) : rawStalk x P ⟶
    TopCat.Presheaf.stalk ((sheafifyC V L).obj P).val.presheaf x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology V) P.presheaf)

theorem germComparison_bijective (P : rawModules V L) :
    Function.Bijective (germComparison x P) := by
  letI : IsIso (germComparison x P) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{0} P.presheaf
  exact ConcreteCategory.bijective_of_isIso _

theorem germComparison_natural (f : P ⟶ Q) (a : rawStalk x P) :
    cochainStalkMap x f (germComparison x P a) =
      germComparison x Q (rawStalkMap x f a) := by
  let S := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
  let m := (PresheafOfModules.toPresheaf (scalarPresheaf V L)).map f
  have e := congrArg S.map (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology V) m)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact congrArg (fun k : rawStalk x P ⟶
    TopCat.Presheaf.stalk ((sheafifyC V L).obj Q).val.presheaf x => k a) e.symm

theorem cochainStalk_injective (f : P ⟶ Q)
    (h : ∀ U : Opens V, x ∈ U → Function.Injective (f.app (op U))) :
    Function.Injective (cochainStalkMap x f) := by
  intro a b hab
  obtain ⟨u, rfl⟩ := (germComparison_bijective x P).surjective a
  obtain ⟨v, rfl⟩ := (germComparison_bijective x P).surjective b
  rw [germComparison_natural, germComparison_natural] at hab
  exact congrArg (fun t => germComparison x P t)
    (rawStalk_injective x f h ((germComparison_bijective x Q).injective hab))

theorem cochainStalk_lift (f : P ⟶ Q) (g : Q ⟶ T)
    (h : ∀ (U : Opens V), x ∈ U → ∀ a : Q.obj (op U), g.app (op U) a = 0 →
      ∃ (D : Opens V) (j : D ⟶ U), x ∈ D ∧
        ∃ b : P.obj (op D), f.app (op D) b = Q.map j.op a)
    (z : cochainStalk x Q) (hz : cochainStalkMap x g z = 0) :
    ∃ y : cochainStalk x P, cochainStalkMap x f y = z := by
  obtain ⟨a, rfl⟩ := (germComparison_bijective x Q).surjective z
  have ha : rawStalkMap x g a = 0 := (germComparison_bijective x T).injective
    ((germComparison_natural x g a).symm.trans
      (hz.trans (map_zero (germComparison x T).hom).symm))
  obtain ⟨b, hb⟩ := rawStalk_lift x f g h a ha
  exact ⟨germComparison x P b, (germComparison_natural x f b).trans
    (congrArg (fun t => germComparison x Q t) hb)⟩

end QHD.StacksBridge.HodgeComparison
