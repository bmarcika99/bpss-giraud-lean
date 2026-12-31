import QHD.Deformation.SpecialFibre
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The scheme-theoretic support of the lifting defect

The subspace of special derivations admitting vertical lifts is an
A-submodule. Thus the quotient carries an action of A modulo its
annihilator, even when the point support has nontrivial thickness.
-/

noncomputable section

namespace QHD.Deformation

universe u

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {π : B →ₐ[K] A} (h : Function.Surjective π) (t : B)

def verticalSubmodule (h : Function.Surjective π) (t : B) :
    Submodule A (Derivation K A A) where
  carrier := ↑(verticalImage π t)
  zero_mem' := (verticalImage π t).zero_mem
  add_mem' := fun hx hy => (verticalImage π t).add_mem hx hy
  smul_mem' := by
    rintro a d ⟨D,hD,red⟩
    obtain ⟨b,rfl⟩ := h a
    refine ⟨b • D,?_,?_⟩
    · change b * D t = 0
      rw [hD,mul_zero]
    · intro z
      change π b * d (π z) = π (b * D z)
      rw [red,map_mul]

abbrev defectModule (h : Function.Surjective π) (t : B) :=
  Derivation K A A ⧸ verticalSubmodule h t

def defectEquiv (h : Function.Surjective π) (t : B) :
    defectModule h t ≃ₗ[K] liftingQuotient π t :=
  (Submodule.Quotient.restrictScalarsEquiv K (verticalSubmodule h t)).symm

abbrev defectIdeal (h : Function.Surjective π) (t : B) : Ideal A :=
  Module.annihilator A (defectModule h t)

abbrev defectRing (h : Function.Surjective π) (t : B) :=
  A ⧸ defectIdeal h t

def defectScalars (h : Function.Surjective π) (t : B) : K →+* defectRing h t :=
  (Ideal.Quotient.mk (defectIdeal h t)).comp (algebraMap K A)

def supportedDefect (h : Function.Surjective π) (t : B) :
    ModuleCat.{u} (defectRing h t) :=
  letI : Module (defectRing h t) (defectModule h t) :=
    (Module.isTorsionBySet_annihilator A (defectModule h t)).module
  ModuleCat.of (defectRing h t) (defectModule h t)

def supportedEquiv (h : Function.Surjective π) (t : B) :
    (ModuleCat.restrictScalars (defectScalars h t)).obj (supportedDefect h t) ≃ₗ[K]
      liftingQuotient π t := by
  let e : (ModuleCat.restrictScalars (defectScalars h t)).obj (supportedDefect h t) ≃ₗ[K]
      defectModule h t :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro c x
        change algebraMap K A c • (show defectModule h t from x) = c • (show defectModule h t from x)
        exact IsScalarTower.algebraMap_smul A c _ }
  exact e.trans (defectEquiv h t)

end QHD.Deformation

#print axioms QHD.Deformation.verticalSubmodule
#print axioms QHD.Deformation.supportedEquiv
