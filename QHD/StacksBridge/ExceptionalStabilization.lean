import StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerQuotientCohomologyBound
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.Basic

/-!
# Stabilization on exceptional thickenings

Elementary restriction, annihilator, and cofinality lemmas. The general
formal-functions proof is retained in GeneralExceptionalStabilization; the
resolution proof uses the natural two-affine Cech boundary instead.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

open Stacks.Cohomology.FormalFunctions Stacks.Cohomology.AffineBase
open Stacks.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-- The radical-annihilator condition implies annihilation by a uniform power. -/
theorem exists_annihilating_power {A : Type u} [CommRing A] [IsNoetherianRing A]
    {M : Type u} [AddCommGroup M] [Module A M] (I : Ideal A)
    (h : I ≤ (Module.annihilator A M).radical) :
    ∃ a : ℕ, I ^ a • (⊤ : Submodule A M) = ⊥ := by
  obtain ⟨a, ha⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (Ideal.fg_of_isNoetherianRing I)
  refine ⟨a, Submodule.le_annihilator_iff.mp ?_⟩
  simpa only [Submodule.annihilator_top] using ha

/-- The actual map to a thickening defined by any ideal sheaf on the source. -/
abbrev idealCohomologyProj (A : Type u) [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (J : X.IdealSheafData) (F : X.Modules) (p n : ℕ) :
    cohomologyOverBase A f p F →ₗ[A]
      cohomologyOverBase A f p (idealPowerQuotient J n F) :=
  (cohomologyOverBaseMap A f p
    (cokernel.π (C := X.Modules) (idealPowerMultiple J n F).ι)).hom

/-- Functoriality of the restriction map for nested ideal-power thickenings. -/
theorem idealCohomologyProj_comp
    (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (J K : X.IdealSheafData) (F : X.Modules) (p n m : ℕ) (h : J ^ n ≤ K ^ m) :
    ((cohomologyOverBaseMap A f p (idealPowerQuotientMap J K n m h (𝟙 F))).hom).comp
        (idealCohomologyProj A f J F p n) = idealCohomologyProj A f K F p m := by
  refine LinearMap.ext fun x => ?_
  have hcomp : ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).map
      (cokernel.π (C := X.Modules) (idealPowerMultiple J n F).ι) ≫
      ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).map
        (idealPowerQuotientMap J K n m h (𝟙 F)) =
      ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).map
        (cokernel.π (C := X.Modules) (idealPowerMultiple K m F).ι) := by
    rw [← Functor.map_comp, idealPowerQuotientMap_π, Category.id_comp]
  have hval := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hcomp) x
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp] at hval
  exact hval

/-- Injectivity passes to a thicker closed subscheme by factorization. -/
theorem injective_idealCohomologyProj_of_pow_le
    (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (J K : X.IdealSheafData) (F : X.Modules) (p n m : ℕ) (h : J ^ n ≤ K ^ m)
    (hinj : Function.Injective (idealCohomologyProj A f K F p m)) :
    Function.Injective (idealCohomologyProj A f J F p n) := by
  intro x y heq
  apply hinj
  have hc := idealCohomologyProj_comp A f J K F p n m h
  rw [← hc]
  change (cohomologyOverBaseMap A f p (idealPowerQuotientMap J K n m h (𝟙 F))).hom
      (idealCohomologyProj A f J F p n x) =
    (cohomologyOverBaseMap A f p (idealPowerQuotientMap J K n m h (𝟙 F))).hom
      (idealCohomologyProj A f J F p n y)
  rw [heq]

/-- Actual cohomology of the ideal-power short exact sequence: vanishing of
    the next cohomology of the submodule implies surjectivity. -/
theorem surjective_idealCohomologyProj_of_isZero
    (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (J : X.IdealSheafData) (F : X.Modules) (p n : ℕ)
    (hz : IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived (p + 1)).obj
      (idealPowerMultiple J n F).toSheafOfModules)) :
    Function.Surjective (idealCohomologyProj A f J F p n) := by
  intro y
  have hex := exact_cohomology_idealPowerQuotient_δ J F n p
  haveI := ModuleCat.subsingleton_of_isZero hz
  have hy : (idealPowerδ J F n p).hom y = 0 := Subsingleton.elim _ _
  exact (hex y).mp hy

end QHD.StacksBridge

#print axioms QHD.StacksBridge.exists_annihilating_power
#print axioms QHD.StacksBridge.surjective_idealCohomologyProj_of_isZero
