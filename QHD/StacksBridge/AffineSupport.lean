import QHD.StacksBridge.SurfaceEuler
import QHD.StacksBridge.SectionsAtZero
import QHD.StacksBridge.OpenSections
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Cohomology on a closed affine support

No reducedness is imposed. Restriction of scalars goes through the actual
structure maps, including the comparison of the two modules of sections
on an affine scheme.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions Stacks.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.AffineSupport

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {K : Type u} [Field K] {X : Scheme.{u}} {R : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- At the top open the extra restriction in the scalar action of
the affine sheaf functor is the identity. -/
def specSections (N : (Spec R).Modules) :
    moduleSpecΓFunctor.obj N ≃ₗ[R]
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
        ((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).obj N) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change r • (show Γ(N, ⊤) from x) =
      (Scheme.ΓSpecIso R).inv.hom r • (show Γ(N, ⊤) from x)
    rw [Scheme.Modules.smul_Spec_def (M := N) (U := ⊤)]
    simp only [show (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ from rfl,
      Functor.map_id_apply]

variable (p : X ⟶ Spec (.of K)) (i : Spec R ⟶ X) [IsClosedImmersion i]
    (σ : K →+* R) (hfactor : i ≫ p = Spec.map (CommRingCat.ofHom σ))

include hfactor in
theorem compatible :
    ((Scheme.ΓSpecIso R).inv.hom).comp σ = i.appTop.hom.comp (baseRingHom K p) := by
  have hcat :
      CommRingCat.ofHom σ ≫ (Scheme.ΓSpecIso R).inv =
        (Scheme.ΓSpecIso (.of K)).inv ≫
          (Spec.map (CommRingCat.ofHom σ)).appTop :=
    Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)
  rw [← hfactor, Scheme.Hom.comp_appTop] at hcat
  simpa [CommRingCat.hom_comp, CommRingCat.hom_ofHom, baseRingHom,
    RingHom.comp_assoc] using congrArg CommRingCat.Hom.hom hcat

/-- This includes the coefficient comparison in every degree. -/
def cohomology (hfactor : i ≫ p = Spec.map (CommRingCat.ofHom σ))
    (N : (Spec R).Modules) (n : ℕ) :
    surfaceH p n ((Scheme.Modules.pushforward i).obj N) ≅
      (ModuleCat.restrictScalars σ).obj
        ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          (((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).rightDerived n).obj N)) := by
  let ψ := (Scheme.ΓSpecIso R).inv.hom
  let φ := baseRingHom K p
  let H := ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived n).obj
    ((Scheme.Modules.pushforward i).obj N)
  let H' := ((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).rightDerived n).obj N
  let a := ModuleCat.restrictScalarsComp'App (RingHom.id K) φ φ rfl H
  let b := (ModuleCat.restrictScalars φ).mapIso
    (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward i N n)
  let c := ModuleCat.restrictScalarsComp'App φ i.appTop.hom (ψ.comp σ)
    (compatible p i σ hfactor) H'
  let d := ModuleCat.restrictScalarsComp'App σ ψ (ψ.comp σ) rfl H'
  exact a.symm ≪≫ b ≪≫ c.symm ≪≫ d

def sections (hfactor : i ≫ p = Spec.map (CommRingCat.ofHom σ)) (M : ModuleCat.{u} R) :
    surfaceH p 0 ((Scheme.Modules.pushforward i).obj (tilde M)) ≃ₗ[K]
      (ModuleCat.restrictScalars σ).obj M := by
  let N := tilde M
  let ψ := (Scheme.ΓSpecIso R).inv.hom
  let e := (ModuleCat.restrictScalars ψ).mapIso
    ((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).rightDerivedZeroIsoSelf.app N)
  let a : M ≅ (ModuleCat.restrictScalars ψ).obj ((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).obj N) :=
    tilde.isoTop M ≪≫ (specSections N).toModuleIso
  exact (cohomology p i σ hfactor N 0 ≪≫
    (ModuleCat.restrictScalars σ).mapIso (e ≪≫ a.symm)).toLinearEquiv

theorem higher (hfactor : i ≫ p = Spec.map (CommRingCat.ofHom σ))
    (N : (Spec R).Modules) [N.IsQuasicoherent] (n : ℕ) (hn : 0 < n) :
    Subsingleton (surfaceH p n ((Scheme.Modules.pushforward i).obj N)) := by
  have hz : IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections (Spec R)).rightDerived n).obj N) :=
    (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      (R := (Spec R).ringCatSheaf) (U := ⊤) n N).mpr
      (Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen (Spec R) N ⊤
        (isAffineOpen_top (Spec R)) n hn)
  have h := ModuleCat.subsingleton_of_isZero hz
  let e := (cohomology p i σ hfactor N n).toLinearEquiv
  exact ⟨fun x y => e.injective (h.elim (e x) (e y))⟩

end QHD.StacksBridge.AffineSupport

#print axioms QHD.StacksBridge.AffineSupport.sections
#print axioms QHD.StacksBridge.AffineSupport.higher
