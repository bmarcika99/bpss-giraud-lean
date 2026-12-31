import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Adjunction.Unique
import StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffinePositiveDegree
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.Cohomology

/-! # Extension of the field of definition in coherent cohomology

Use the finite affine Čech comparison over the global section rings of the
two spectra. Transport both actions through Γ(Spec K) ≅ K before reading
the resulting isomorphism as an equivalence on tensor products.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.SectionsBaseChange (baseRestrictScalars le_preimage_top)
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

section Scalars

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

/-- Restriction along an isomorphism extends scalars along its inverse. -/
def restrictAsExtension (e : R ≃+* A) :
    ModuleCat.restrictScalars.{u} e.toRingHom ≅
      ModuleCat.extendScalars.{u,u,u} e.symm.toRingHom := by
  let E : ModuleCat.{u} A ≌ ModuleCat.{u} R :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  exact E.toAdjunction.leftAdjointUniq (ModuleCat.extendRestrictScalarsAdj.{u,u,u} e.symm.toRingHom)

/-- Change coordinates on both rings of an extension of scalars. -/
def extendInCoordinates (a : R ≃+* A) (b : S ≃+* B)
    (φ : R →+* S) (ψ : A →+* B)
    (h : φ.comp a.symm.toRingHom = b.symm.toRingHom.comp ψ) (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars φ).obj ((ModuleCat.restrictScalars a.toRingHom).obj M) ≅
      (ModuleCat.restrictScalars b.toRingHom).obj ((ModuleCat.extendScalars ψ).obj M) :=
  (ModuleCat.extendScalars φ).mapIso ((restrictAsExtension a).app M) ≪≫
    ((ModuleCat.extendScalarsComp a.symm.toRingHom φ).app M).symm ≪≫
    eqToIso (congrArg (fun t : A →+* S => (ModuleCat.extendScalars t).obj M) h) ≪≫
    (ModuleCat.extendScalarsComp ψ b.symm.toRingHom).app M ≪≫
    ((restrictAsExtension b).app ((ModuleCat.extendScalars ψ).obj M)).symm

/-- An arbitrary algebra structure need not use the definitional scalar
action of restriction along its algebra map. -/
def tensorAsExtension [alg : Algebra R S] (M : ModuleCat.{u} R) :
    (S ⊗[R] M) ≃ₗ[S] (ModuleCat.extendScalars (algebraMap R S)).obj M := by
  suffices ∀ f : R →+* S, f.toAlgebra = alg →
      (S ⊗[R] M) ≃ₗ[S] (ModuleCat.extendScalars f).obj M from
    this (algebraMap R S) (toAlgebra_algebraMap (R := R) (S := S))
  intro f h
  subst alg
  letI : Algebra R S := f.toAlgebra
  exact LinearEquiv.refl S _

end Scalars

variable {K L : Type u} [Field K] [Field L] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K))

def fieldCoordinates (K : Type u) [Field K] : K ≃+* Γ(Spec (.of K), ⊤) :=
  (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv

abbrev cohomologyOnSpec (F : X.Modules) (q : ℕ) :=
  (baseRestrictScalars p).obj
    (((_root_.SheafOfModules.evaluation.{u} X.ringCatSheaf
      (op (⊤ : X.Opens))).rightDerived q).obj F)

def fieldCoordinatesIso (F : X.Modules) (q : ℕ) :
    cohomologyOverField K p F q ≅
      (ModuleCat.restrictScalars (fieldCoordinates K).toRingHom).obj
        (cohomologyOnSpec p F q) :=
  ModuleCat.restrictScalarsComp'App (fieldCoordinates K).toRingHom
    (p.appLE ⊤ ⊤ (le_preimage_top p ⊤)).hom
    ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ ⊤ le_top).hom (RingHom.ext fun _ => rfl)
    (((_root_.SheafOfModules.evaluation.{u} X.ringCatSheaf
      (op (⊤ : X.Opens))).rightDerived q).obj F)

theorem fieldCoordinates_comm (φ : K →+* L) :
    φ.comp (fieldCoordinates K).symm.toRingHom =
      (fieldCoordinates L).symm.toRingHom.comp
        ((Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top).hom := by
  let f := CommRingCat.ofHom φ
  have e : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    (Spec.map f).appLE_eq_app
  have h : (Scheme.ΓSpecIso (.of K)).hom ≫ f =
      (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso (.of L)).hom := by
    rw [e, Scheme.ΓSpecIso_naturality]
  exact RingHom.ext fun x => ConcreteCategory.congr_hom h x

variable [Algebra K L] (g : Y ⟶ X) (r : Y ⟶ Spec (.of L))
  (sq : IsPullback g r p (Spec.algebraMap K L))

/-- The isomorphism uses the Čech comparison of Stacks 02KH in every
degree. There is no properness or finite-dimensionality requirement. -/
def fieldCohomologyExtension [IsSeparated p] [QuasiCompact p]
    (F : X.Modules) [F.IsQuasicoherent] (q : ℕ) :
    (L ⊗[K] cohomologyOverField K p F q) ≃ₗ[L]
      cohomologyOverField L r ((Scheme.Modules.pullback g).obj F) q := by
  let φ := algebraMap K L
  let f := Spec.map (CommRingCat.ofHom φ)
  letI : Flat f := (Flat.SpecMap_iff (f := CommRingCat.ofHom φ)).mpr
    (RingHom.Flat.of_isField (Field.toIsField K) φ)
  have h : IsPullback g r p f := sq
  let e := (AlgebraicGeometry.nonempty_cohomologyBaseChangeIso h F q).some
  let t := extendInCoordinates (fieldCoordinates K) (fieldCoordinates L) φ
    (f.appLE ⊤ ⊤ le_top).hom (fieldCoordinates_comm φ) (cohomologyOnSpec p F q)
  exact (tensorAsExtension (S := L) (cohomologyOverField K p F q)).trans
    (((ModuleCat.extendScalars φ).mapIso (fieldCoordinatesIso p F q) ≪≫ t ≪≫
      (ModuleCat.restrictScalars (fieldCoordinates L).toRingHom).mapIso e ≪≫
      (fieldCoordinatesIso r ((Scheme.Modules.pullback g).obj F) q).symm).toLinearEquiv)

end QHD.StacksBridge.HodgeComparison
