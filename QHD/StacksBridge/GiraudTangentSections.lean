import QHD.StacksBridge.GiraudResolutionLifting
import QHD.StacksBridge.ProperFiniteness

/-! # The tangent module over the local base

Properness gives finite global functions. Normality and the fraction
calculation identify them with A. Conjugating the action on functions
then identifies global vector fields with Der_K(A,A), A-linearly.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.TangentLift

open OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {K A R : Type u} [Field K] [CommRing A] [baseAlg : Algebra K A] [CommRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- Finite birational extension of a normal domain. -/
theorem finite_birational [IsDomain A] [IsIntegrallyClosed A] [IsDomain R]
    (π : A →+* R) (inj : Function.Injective π) (frac : Fractions π)
    (fin : letI := π.toAlgebra; Module.Finite A R) : Function.Bijective π := by
  let j := algebraMap R (FractionRing R)
  letI : Algebra A R := π.toAlgebra
  letI : IsScalarTower A R (FractionRing R) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsFractionRing A (FractionRing R) := fraction_field π inj frac
  letI : Module.Finite A R := fin
  refine ⟨inj,?_⟩
  intro r
  have hr : _root_.IsIntegral A r := Algebra.IsIntegral.isIntegral r
  have h : _root_.IsIntegral A (j r) := hr.algebraMap
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  exact ⟨a,IsFractionRing.injective R (FractionRing R) ha⟩

abbrev sectionsOver (f : X ⟶ Spec (.of A)) (F : X.Modules) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars (baseRingHom A f)).obj ((sectionsModuleFunctor X).obj F)

def zeroSections (f : X ⟶ Spec (.of A)) (F : X.Modules) :
    cohomologyOverBase A f 0 F ≃ₗ[A] sectionsOver f F :=
  ((ModuleCat.restrictScalars (baseRingHom A f)).mapIso
    ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.app F)).toLinearEquiv

theorem pull_top (f : X ⟶ Spec (.of A)) (a : A) :
    pull f ⊤ a = baseRingHom A f a := by
  exact congrArg (fun m : Γ(X,⊤) ⟶ Γ(X,⊤) => m (baseRingHom A f a))
    (X.presheaf.map_id (op ⊤))

theorem global_functions [IsIntegral X] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] [IsProper f] [(structureModule X).IsCoherent]
    (h : Lifts K f) : Function.Bijective (pull f ⊤) := by
  have eq : pull f ⊤ = baseRingHom A f := RingHom.ext (pull_top f)
  rw [eq]
  -- Use the exact restricted-scalar module carried by `sectionsOver`.
  letI : Module A Γ(X,⊤) := (sectionsOver f (structureModule X)).isModule
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  apply finite_birational _ h.1 h.2.1
  letI : Module.Finite A (cohomologyOverBase A f 0 (structureModule X)) :=
    proper_cohomology_finite A f (structureModule X) 0
  exact Module.Finite.equiv (zeroSections f (structureModule X))

/-- Descent along a bijective map of coefficient algebras. -/
theorem descend [Algebra K R] (π : A →ₐ[K] R) (bij : Function.Bijective π)
    (d : Derivation K R R) : ∃ D : Derivation K A A, ∀ a, π (D a) = d (π a) := by
  let e := AlgEquiv.ofBijective π bij
  let l := e.symm.toLinearMap.comp (d.toLinearMap.comp e.toLinearMap)
  have he (a : A) : e (l a) = d (e a) := e.apply_symm_apply _
  have rule (a b : A) : l (a*b) = a • l b + b • l a := by
    apply e.injective
    rw [he,map_mul,d.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,he,he]
  exact ⟨Derivation.mk' l rule,he⟩

/-- The bijection is linear over the local ring, as needed for depth. -/
theorem sections_equiv [IsIntegral X] [IsDomain A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] [IsProper f] [(structureModule X).IsCoherent]
    (h : Lifts K f) :
    Nonempty (sectionsOver f (tangent K f) ≃ₗ[A] Derivation K A A) := by
  letI := sectionAlgebra (algebraMap K A) f ⊤
  let π := Wedge.baseSection (K := K) f ⊤
  have bij : Function.Bijective π := global_functions h
  let E := sectionsOver f (tangent K f)
  let δ : Γ(tangent K f,⊤) →ₗ[Γ(X,⊤)]
      Derivation K Γ(X,⊤) Γ(X,⊤) := act K f ⊤
  have ex (s : E) : ∃ D : Derivation K A A, ∀ a, π (D a) =
      δ (s : Γ(tangent K f,⊤)) (π a) :=
    descend π bij (δ (s : Γ(tangent K f,⊤)))
  choose d hd using ex
  let l : E →ₗ[A] Derivation K A A := {
    toFun := d
    map_add' := by
      intro s t
      apply Derivation.ext
      intro a
      change d (s+t) a = d s a + d t a
      apply bij.1
      rw [hd,map_add π,hd,hd]
      change δ ((s : Γ(tangent K f,⊤)) + (t : Γ(tangent K f,⊤))) (π a) =
        δ (s : Γ(tangent K f,⊤)) (π a) + δ (t : Γ(tangent K f,⊤)) (π a)
      calc
        _ = (δ (s : Γ(tangent K f,⊤)) + δ (t : Γ(tangent K f,⊤))) (π a) := by
          exact congrArg (fun D : Derivation K Γ(X,⊤) Γ(X,⊤) => D (π a))
            (δ.map_add (s : Γ(tangent K f,⊤)) (t : Γ(tangent K f,⊤)))
        _ = _ := rfl
    map_smul' := by
      intro b s
      apply Derivation.ext
      intro a
      change d (b • s) a = b * d s a
      apply bij.1
      rw [hd,map_mul π,hd]
      change δ (baseRingHom A f b • (s : Γ(tangent K f,⊤))) (π a) =
        pull f ⊤ b * δ (s : Γ(tangent K f,⊤)) (π a)
      calc
        _ = (baseRingHom A f b • δ (s : Γ(tangent K f,⊤))) (π a) := by
          exact congrArg (fun D : Derivation K Γ(X,⊤) Γ(X,⊤) => D (π a))
            (δ.map_smul (baseRingHom A f b) (s : Γ(tangent K f,⊤)))
        _ = baseRingHom A f b * δ (s : Γ(tangent K f,⊤)) (π a) := rfl
        _ = _ := by rw [pull_top] }
  refine ⟨LinearEquiv.ofBijective l ⟨?_,?_⟩⟩
  · intro s t eq
    apply h.2.2.1 s t
    intro a
    change δ s (π a) = δ t (π a)
    change d s = d t at eq
    rw [← hd,← hd,eq]
  · intro D
    obtain ⟨s,hs⟩ := h.2.2.2 D
    refine ⟨s,?_⟩
    apply Derivation.ext
    intro a
    exact bij.1 ((hd s a).trans (hs a))

end QHD.StacksBridge.TangentLift
