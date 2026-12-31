import QHD.StacksBridge.RelativeTangentBaseChange
import QHD.StacksBridge.ResolutionPushforward
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Stalk
import Mathlib.RingTheory.Etale.Kaehler

/-! # Restriction of absolute tangent sheaves to the local resolution

The projection to the compact resolution is a flat preimmersion. The
stalk calculation needs no finite presentation of this projection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.SheafHomPullback
open scoped ModuleCat.Algebra TensorProduct

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 550000

variable {X Y Z S : Scheme.{u}}

theorem cotangent_flat_preimmersion (h : X ⟶ Z) [Flat h] [IsPreimmersion h]
    (p : Z ⟶ S) :
    IsIso (Scheme.Hom.relativeDifferentialsMap h p (h ≫ p) (𝟙 S)
      (Category.comp_id (h ≫ p)).symm) := by
  apply Scheme.Hom.isIso_relativeDifferentialsMap_of_stalk
  intro x
  let R : Type u := S.presheaf.stalk (p (h x))
  let A : Type u := Z.presheaf.stalk (h x)
  let B : Type u := X.presheaf.stalk x
  letI : Algebra R A := (p.stalkMap (h x)).hom.toAlgebra
  letI : Algebra R B := ((h ≫ p).stalkMap x).hom.toAlgebra
  letI : Algebra A B := (h.stalkMap x).hom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' (by
    change ((h ≫ p).stalkMap x).hom = (h.stalkMap x).hom.comp (p.stalkMap (h x)).hom
    erw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp] <;> rfl)
  letI := isIso_stalkMap_of_flat_isPreimmersion h x
  let e : A ≃ₐ[A] B := AlgEquiv.ofBijective (Algebra.ofId A B)
    (ConcreteCategory.bijective_of_isIso (h.stalkMap x))
  letI : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_equiv e
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  refine ⟨E,?_⟩
  intro a
  change E (1 ⊗ₜ[A] KaehlerDifferential.D R A a) =
    KaehlerDifferential.D R B (algebraMap A B a)
  apply E.symm.injective
  exact (E.symm_apply_apply _).trans
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap R A B a).symm

def tangent_flat_preimmersion (h : X ⟶ Z) [Flat h] [IsPreimmersion h]
    (p : Z ⟶ S) [LocallyOfFinitePresentation p] :
    (Scheme.Modules.pullback h).obj (relativeTangentSheaf p) ≅ relativeTangentSheaf (h ≫ p) := by
  letI := cotangent_flat_preimmersion h p
  let e := asIso (Scheme.Hom.relativeDifferentialsMap h p (h ≫ p) (𝟙 S)
    (Category.comp_id (h ≫ p)).symm)
  let d := dualModelOfIso e (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso h.toLRSHom.toShHom)
  letI : p.relativeDifferentials.IsFinitePresentation :=
    Scheme.Hom.isFinitePresentation_relativeDifferentials p
  have hm := isIso_pullbackSheafHomMap h.toLRSHom.toShHom p.relativeDifferentials
    (structureModule Z) (dualModel p.relativeDifferentials) d (fun x => Flat.stalkMap h x)
  exact @asIso _ _ _ _ (pullbackSheafHomMap h.toLRSHom.toShHom p.relativeDifferentials
    (structureModule Z) (dualModel p.relativeDifferentials) d) hm

variable {K : Type u} [Field K] (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    (x : Y) [Algebra K (Y.presheaf.stalk x)]

theorem fromStalk_over_field
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (baseRingHom K p k)) :
    Y.fromSpecStalk x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk x))) := by
  let A := Y.presheaf.stalk x
  let a := CommRingCat.ofHom (algebraMap K (Y.presheaf.stalk x))
  apply ext_to_Spec
  change (Scheme.ΓSpecIso (.of K)).inv ≫ (Y.fromSpecStalk x ≫ p).appTop =
    (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map a).appTop
  rw [← Scheme.ΓSpecIso_inv_naturality,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop]
  have hc : (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) = a := by
    ext k
    exact (coeff k).symm
  change (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) ≫
    (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (𝟙 _) = _
  erw [(Spec A).presheaf.map_id,Category.comp_id]
  simpa only [Category.assoc] using!
    congrArg (fun m : CommRingCat.of K ⟶ A => m ≫ (Scheme.ΓSpecIso A).inv) hc

/-- Pulling back the resolved tangent sheaf along the localization
gives the absolute K-tangent sheaf used in the resolution bound. -/
def stalk_tangent [LocallyOfFinitePresentation (ρ ≫ p)]
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (baseRingHom K p k)) :
    stalkBaseChangeModule ρ (tangentSheaf (ρ ≫ p)) x ≅
      tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
        (stalkBaseChangeStructure ρ x)) := by
  have sq := (IsPullback.of_hasPullback ρ (Y.fromSpecStalk x)).flip
  letI : Flat (stalkBaseChangeι ρ x) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq (flat_fromSpecStalk Y x)
  letI : IsPreimmersion (stalkBaseChangeι ρ x) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback sq inferInstance
  have h : stalkBaseChangeι ρ x ≫ ρ ≫ p =
      resolutionOver (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) := by
    unfold resolutionOver
    rw [← fromStalk_over_field p x coeff,← Category.assoc,← Category.assoc,
      show stalkBaseChangeι ρ x ≫ ρ = stalkBaseChangeStructure ρ x ≫ Y.fromSpecStalk x
        from pullback.condition]
  rw [← h]
  exact tangent_flat_preimmersion (stalkBaseChangeι ρ x) (ρ ≫ p)

end QHD.StacksBridge.Leray
